#!/usr/bin/env python3
"""Draw the import graph between the project's Lean files.

Usage:
  scripts/depgraph.py                     # print Graphviz DOT to stdout
  scripts/depgraph.py -o deps.svg         # render (format from the extension: svg, png, pdf, dot)
  scripts/depgraph.py --reduce -o deps.svg  # drop edges implied by a longer path

Nodes are grouped by folder. Solid edges are `public import`s, dashed edges are private
`import`s. `*Def` files are shaded and `Theorem` files are drawn bold. An edge `A -> B` means
`A` imports `B`. Rendering needs Graphviz's `dot` on the PATH.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "PonceletAG"
IMPORT_RE = re.compile(rf"^(public\s+)?import\s+(?:all\s+)?({LIB}(?:\.[\w']+)+)\s*$", re.M)


def collect():
    """Map each module to its project imports: {module: {imported: is_public}}."""
    graph = {}
    for path in sorted((ROOT / LIB).rglob("*.lean")):
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        deps = {}
        for public, target in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            deps[target] = deps.get(target, False) or bool(public)
        graph[mod] = deps
    return graph


def reduce(graph):
    """Transitive reduction: drop `u -> v` when `v` is reachable from `u` through another import."""
    def reachable(start, skip):
        seen, stack = set(), [d for d in graph.get(start, {}) if d != skip]
        while stack:
            n = stack.pop()
            if n not in seen:
                seen.add(n)
                stack.extend(graph.get(n, {}))
        return seen

    return {u: {v: p for v, p in deps.items() if v not in reachable(u, v)}
            for u, deps in graph.items()}


def to_dot(graph):
    short = lambda m: m[len(LIB) + 1:]
    folders = {}
    for mod in graph:
        parts = short(mod).split(".")
        folders.setdefault(".".join(parts[:-1]), []).append(mod)

    out = ["digraph PonceletAG {",
           '  rankdir=BT; newrank=true; node [shape=box, style="rounded,filled", '
           'fillcolor=white, fontname="Helvetica", fontsize=11];',
           '  edge [color="#555555", arrowsize=0.6];']
    for i, (folder, mods) in enumerate(sorted(folders.items())):
        indent = "  "
        if folder:
            out.append(f'  subgraph cluster_{i} {{ label="{folder}/"; style="rounded"; '
                       'color="#999999"; fontname="Helvetica-Bold";')
            indent = "    "
        for mod in sorted(mods):
            name = short(mod).split(".")[-1]
            attrs = [f'label="{name}"']
            if name.endswith("Def") or name == "Def":
                attrs.append('fillcolor="#dbe9f6"')
            if name == "Theorem":
                attrs.append('penwidth=2.5, fontname="Helvetica-Bold"')
            out.append(f'{indent}"{mod}" [{", ".join(attrs)}];')
        if folder:
            out.append("  }")
    for u, deps in sorted(graph.items()):
        for v, public in sorted(deps.items()):
            if v in graph:
                style = "" if public else ' [style=dashed]'
                out.append(f'  "{u}" -> "{v}"{style};')
    out.append("}")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-o", "--output", help="output file; the extension picks the format")
    ap.add_argument("--reduce", action="store_true", help="apply transitive reduction")
    args = ap.parse_args()

    graph = collect()
    if args.reduce:
        graph = reduce(graph)
    dot = to_dot(graph)

    if not args.output:
        sys.stdout.write(dot)
        return
    out = Path(args.output)
    fmt = out.suffix.lstrip(".") or "svg"
    if fmt == "dot":
        out.write_text(dot, encoding="utf-8")
    else:
        subprocess.run(["dot", f"-T{fmt}", "-o", str(out)], input=dot, text=True, check=True)
    edges = sum(len(d) for d in graph.values())
    print(f"wrote {out} ({len(graph)} files, {edges} edges)", file=sys.stderr)


if __name__ == "__main__":
    main()
