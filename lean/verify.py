"""Rebuild from source with one Mathlib import for OpenAI's dependency graph.

Usage from lean/: lake env python3 verify.py
No source is replaced. Every object file checked here is rebuilt in a new
temporary directory. A standard modular Lake build is also supported.
"""
from __future__ import annotations
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
UP = "OAI.Combinatorics.TriangleRemoval.Main"
EXPECTED = "d24a88d140d153aaec53c5ef9624109a18e338ae8f4e9c1113864d81ef5939d3"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

def source(name):
    return Path(name.replace(".", "/") + ".lean")

def imports(name):
    return re.findall(r"^import (\S+)", source(name).read_text(), re.M)

def compact():
    seen = set()
    parts = ["import Mathlib\n"]
    def visit(name):
        if name in seen or name == "Mathlib":
            return
        if not name.startswith("OAI.Combinatorics.TriangleRemoval."):
            raise ValueError(name)
        for dep in imports(name):
            visit(dep)
        seen.add(name)
        body = re.sub(r"^import .*\n", "", source(name).read_text(), flags=re.M)
        parts.append("\n-- upstream module " + name + "\n" + body)
    visit(UP)
    merged = "".join(parts)
    if len(seen) != 287 or hashlib.sha256(merged.encode()).hexdigest() != EXPECTED:
        raise ValueError("OpenAI source bundle differs from the pinned input")
    print("Verified 287 upstream modules, compact SHA256", EXPECTED, flush=True)
    return merged

def run():
    os.chdir(ROOT)
    subprocess.run(["lean", "--version"], check=True)
    (ROOT/".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".lake") as tmp:
        build = Path(tmp).resolve()
        env = os.environ.copy()
        path = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(build), *path])
        def check(name, generated=False):
            filename = source(name)
            obj = build / filename.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            cmd = ["lean", "-j3", "-DautoImplicit=false", "-o", str(obj), str(filename)]
            print("Checking", name, flush=True)
            out = subprocess.run(cmd, cwd=build if generated else ROOT,
                capture_output=True, text=True, env=env)
            if out.stdout:
                print(out.stdout, end="", flush=True)
            if out.stderr:
                print(out.stderr, end="", flush=True)
            out.check_returncode()
            return out.stdout
        merged = compact()
        p = build / source(UP)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(merged)
        check(UP, True)
        grouped = "--compact" in sys.argv
        local = ["import " + UP + "\n"]
        checked = {UP}
        def visit(name):
            if name in checked:
                return
            for dep in imports(name):
                visit(dep)
            checked.add(name)
            if grouped:
                body = re.sub(r"^import .*\n", "", source(name).read_text(), flags=re.M)
                local.append("\n-- " + name + "\nsection\n" + body + "\nend\n")
                return
            return check(name)
        audit = visit("Audit")
        if grouped:
            print("Grouped local modules including audit in dependency order", flush=True)
            (build / source("Grouped")).write_text("".join(local))
            audit = check("Grouped", True)
        wanted = set(re.findall(r"^#print axioms (\S+)", source("Audit").read_text(), re.M))
        found = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", audit))
        if set(found) != wanted or "JSP960.terminal_results" not in wanted:
            raise RuntimeError("Incomplete audit")
        for name, values in found.items():
            if not {a.strip() for a in values.split(",")} <= ALLOWED:
                raise RuntimeError((name, values))
        print("PASS", len(checked)-2, "local modules and", len(wanted), "axiom checks")

if __name__ == "__main__":
    run()
