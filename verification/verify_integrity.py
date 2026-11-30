#!/usr/bin/env python3
"""Check every release artifact and the exact local proof import closure."""
from pathlib import Path
import hashlib, json, re
root=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'MANIFEST-SHA256.json').read_text())
for name,want in m['files'].items():
    path=root/name
    assert path.is_file() and digest(path)==want,name
c=json.loads((root/'verification/lean-2026-11-30/source-closure.json').read_text())
local=c['modules'];visited=set();stack=list(c['roots'])
while stack:
    n=stack.pop()
    if n in visited:continue
    visited.add(n);r=local[n];p=root/'lean'/r['source']
    assert digest(p)==r['sha256'],n
    deps=[v for line in re.findall(r'^import\s+([^\n]+)',p.read_text(),re.M) for v in line.split() if re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*',v)]
    assert deps==r['imports'],n
    for d in deps:
        if d in local:stack.append(d)
        else:assert d in c['direct_external_imports'] and not d.startswith(('CampaignII','ResearchLab')),(n,d)
assert visited==set(local)
for n,h in c['configuration_sha256'].items():assert digest(root/'lean'/n)==h,n
print(f"PASS: {len(m['files'])} artifact hashes and {len(local)} exact source modules")
