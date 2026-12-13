"""Prepare a local copy of the cited OAI Lean sources (Apache-2.0).

Original module names keep their namespaces. Only import paths are prefixed.
Patch and source hashes provide a reproducible record. Never modifies Lake
packages. Run from the problem directory.
"""
from pathlib import Path
import argparse,hashlib,re,subprocess,shutil,sys
from concurrent.futures import ThreadPoolExecutor
from urllib.request import urlopen

REV='0a7d702ba75db81ba09de7600adeefcd637588c1'
BASE=f'https://raw.githubusercontent.com/openai/math/{REV}/'
TARGETS=['BorelTransfer','PaletteTransport','GraphPatches','ContinuumLimits']
RAW=Path('literature/raw/oai')
ED=Path('OAI')
STAMP="""/- Adapted from openai/math, lean/{name}
   at {rev} (Apache-2.0).
   Local changes: module paths, Lean 4.33.1 compatibility. See OAI/README.md. -/
"""
def retrieve(url,p):
    if not p.is_file():
        p.parent.mkdir(exist_ok=True,parents=True)
        for _ in range(4):
            try:
                with urlopen(url,timeout=40) as u: b=u.read()
                p.write_bytes(b)
                break
            except Exception as e: print(e,url,file=sys.stderr)
    return p.read_bytes()
def source(name):
    text=retrieve(BASE+'lean/'+name,RAW/name).decode()
    return re.findall(r'^import (OAI\.[^\s]+)',text,re.M)
def files():
    todo={'OAI.Geometry.PlaneColoring.'+m for m in TARGETS}
    seen=set()
    with ThreadPoolExecutor(5) as ex:
        while todo:
            seen.update(todo)
            todo=set().union(*ex.map(source,[m.replace('.','/')+'.lean' for m in todo]))-seen
    return sorted([Path(m.replace('.','/')+'.lean') for m in seen])
def transformed(name):
    orig=(RAW/name).read_text()
    return STAMP.format(name=name,rev=REV)+re.sub(r'^import OAI\.', 'import Problems.DiskFive.OAI.',orig,flags=re.M)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['init','record','check'])
    a=ap.parse_args()
    if a.mode=='init':
        ED.mkdir(exist_ok=True)
        (ED/'LICENSE').write_bytes(retrieve(BASE+'LICENSE',Path('literature/raw/oai_LICENSE')))
    ff=files()
    sha=''.join(hashlib.sha256((RAW/p).read_bytes()).hexdigest()+'  '+p.as_posix()+'\n' for p in ff)
    manifest=ED/'original.sha256'
    if not manifest.is_file() and a.mode=='init': manifest.write_text(sha)
    if sha!=manifest.read_text(): sys.exit('Upstream hash mismatch')
    if a.mode=='init':
        for p in ff:
            if not p.is_file():
                p.parent.mkdir(exist_ok=True,parents=True)
                p.write_text(transformed(p))
    else:
        import difflib
        s=''.join(''.join(difflib.unified_diff(transformed(p).splitlines(True),p.read_text().splitlines(True),'a/'+str(p),'b/'+str(p))) for p in ff)
        diff=ED/'compat.patch'
        if a.mode=='record': diff.write_text(s)
        elif diff.read_text()!=s: sys.exit('Local changes differ from compat.patch')
    print(len(ff),'modules, upstream sha256 list',hashlib.sha256(sha.encode()).hexdigest())
if __name__=='__main__':main()
