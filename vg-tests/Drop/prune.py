"""prune.py PROGRAM.json FN.. > small.json: the program with only the functions reachable from FN.. (and itself unchanged otherwise)"""
import sys,json
d=json.load(open(sys.argv[1])); fns={k:g for k,g in d['functions']}
print({k:(type(v).__name__,len(v) if hasattr(v,'__len__') else v) for k,v in d.items()},file=sys.stderr)
def refs(x,out):
    if isinstance(x,dict):
        for k,v in x.items():
            if k=='FnPointer' and isinstance(v,int): out.add(v)
            refs(v,out)
    elif isinstance(x,list):
        for v in x: refs(v,out)
seen=set(); todo=[int(a) for a in sys.argv[2:]]
while todo:
    f=todo.pop()
    if f in seen: continue
    seen.add(f); o=set(); refs(fns[f],o); todo+=list(o)
d['functions']=[p for p in d['functions'] if p[0] in seen]
print(sorted(seen),file=sys.stderr)
json.dump(d,sys.stdout,separators=(',',':'))
