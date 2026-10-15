"""Pre-compiler closure of declared Rust files and literal include dependencies.
All cfg branches are conservatively checked. Generated OUT_DIR includes require
bound build.rs and its kernel inputs; their compiler generation remains Gate's job.
This is repository maintenance, never native HNN machinery.
"""
from pathlib import Path
import json,re,hashlib,sys

TOKEN=re.compile(r'//[^\n]*|/\*|(?:br|r)(?P<h>\#*)".*?"(?P=h)|"(?:\\.|[^"\\])*"|b?\'(?:\\.|[^\'\\])\'|[A-Za-z_][A-Za-z_0-9]*|[^\s]',re.S)
def tokens(text):
    out=[];at=0
    while match:=TOKEN.search(text,at):
        value=match.group();at=match.end()
        if value=='/*':
            depth=1
            while depth:
                item=re.search(r'/\*|\*/',text[at:])
                if item is None:raise ValueError('unterminated source comment')
                at+=item.end();depth+=1 if item.group()=='/*' else -1
        elif not value.startswith('//'):out.append(value)
    return out

def relative(root,path):
    try:return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:return None

def verify(root,manifest,overrides=None):
    root=Path(root);edges=[];missing=[];generated=[];overrides=overrides or {}
    for name in manifest:
        if not name.endswith('.rs'):continue
        path=root/name;t=tokens(overrides.get(name,path.read_text()));stack=[];inline_at={};attrs={}
        base=path.parent if path.name in ('lib.rs','main.rs','mod.rs') else path.parent/path.stem
        for i,value in enumerate(t):
            inline=[s for s in stack if s is not None]
            if value=='#' and t[i+1:i+4]==['[','path','='] and i+4<len(t):
                raw=t[i+4]
                if raw.startswith('"'):attrs[len(stack)]=json.loads(raw)
            if value=='mod' and i+2<len(t) and re.fullmatch(r'[A-Za-z_]\w*',t[i+1]):
                module=t[i+1];form=t[i+2];attribute=attrs.pop(len(stack),None)
                if form=='{':inline_at[i+2]=module
                elif form==';':
                    if attribute is not None:
                        candidates=[path.parent.joinpath(*inline,attribute),base.joinpath(*inline,attribute)]
                    else:
                        candidates=[base.joinpath(*inline,module+'.rs'),base.joinpath(*inline,module,'mod.rs')]
                    candidates=list(dict.fromkeys(relative(root,c) for c in candidates));found=[n for n in candidates if n in manifest]
                    if found:edges.append(dict(owner=name,module=module,inputs=found))
                    else:missing.append(dict(owner=name,module=module,candidates=candidates))
            if value in ('include','include_bytes','include_str') and t[i+1:i+3]==['!','(']:
                if i+3<len(t) and t[i+3].startswith('"'):
                    candidate=relative(root,path.parent/json.loads(t[i+3]));
                    if candidate in manifest:edges.append(dict(owner=name,include=candidate))
                    else:missing.append(dict(owner=name,include=candidate))
                elif t[i+3:i+5]==['concat','!']:
                    end=i+5;balance=1
                    # Gather the concat invocation through its own matching parens.
                    begin=end
                    if t[end]=='(':end+=1
                    while end<len(t) and balance:
                        if t[end]=='(':balance+=1
                        if t[end]==')':balance-=1
                        end+=1
                    group=t[begin:end];strings=[json.loads(s) for s in group if s.startswith('"')]
                    crate=path.parent
                    while crate!=root and not (crate/'Cargo.toml').is_file():crate=crate.parent
                    if 'CARGO_MANIFEST_DIR'in strings:
                        suffix=''.join(s for s in strings if s!='CARGO_MANIFEST_DIR');candidate=relative(root,Path(str(crate)+suffix))
                        if candidate in manifest:edges.append(dict(owner=name,include=candidate))
                        else:missing.append(dict(owner=name,include=candidate))
                    elif 'OUT_DIR'in strings:
                        build=relative(root,crate/'build.rs');kernels=[n for n in manifest if n.startswith(relative(root,crate)+'/kernels/')]
                        if build in manifest and kernels:generated.append(dict(owner=name,build=build,kernel_inputs=kernels))
                        else:missing.append(dict(owner=name,generated_include=strings,build=build))
                    else:missing.append(dict(owner=name,unresolved_include=strings))
            if value=='{':stack.append(inline_at.get(i))
            if value=='}':
                if stack:stack.pop()
                attrs={depth:p for depth,p in attrs.items() if depth<=len(stack)}
    return dict(complete=not missing,declared_edges=edges,generated_includes=generated,unresolved=missing)

if __name__=='__main__':
    run=Path(sys.argv[1]);manifest=json.loads((run/'SOURCE.json').read_text());root=run/'source';result=verify(root,manifest)
    result['source_sha256']=hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest()
    result['hash_mismatches']=[n for n,h in manifest.items() if not(root/n).is_file() or hashlib.sha256((root/n).read_bytes()).hexdigest()!=h]
    result['complete']=result['complete'] and not result['hash_mismatches']
    (run/'MODULE_CLOSURE.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(complete=result['complete'],edges=len(result['declared_edges']),generated=len(result['generated_includes']),unresolved=result['unresolved'],hash_mismatches=result['hash_mismatches'])))
    sys.exit(0 if result['complete'] else 1)
