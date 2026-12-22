# tla_roots_to_json.py ROOTS.txt OUT.json: the output of TLC's parser (SANY) for each root, as data.
# Written by scripts/tlc/measure_tla_fixtures.sh; never edit the JSON by hand.
# SANY prints absolute paths in some messages. Each is written as data in a form that holds no machine and no
# person: a path under the library folder is <LIBRARY>/..., under the examples folder <EXAMPLES>/..., under the
# fixtures folder it is relative to tests/fixtures/tla-input, under the repository relative to the repository
# root, and a jar:file:...! entry is jar:file:<JAR>!. The generator fails on any absolute path that is left.
# Folders come from the environment of measure_tla_fixtures.sh: TALIA_TLA_LIBRARY, TALIA_TLA_EXAMPLES (optional),
# TALIA_MEASURE_FIXTURES, TALIA_MEASURE_ROOT.
import json,os,re,sys
src,out=sys.argv[1],sys.argv[2]
def _forms(path):
    path=path.rstrip('/')
    return {path,os.path.realpath(path)} if path else set()
_named=[]
for var,name in (('TALIA_TLA_LIBRARY','<LIBRARY>'),('TALIA_TLA_EXAMPLES','<EXAMPLES>'),('TALIA_MEASURE_FIXTURES',''),('TALIA_MEASURE_ROOT','')):
    for f in _forms(os.environ.get(var,'')): _named.append((f,name))
_named.sort(key=lambda t:-len(t[0]))
def normalize(text):
    text=re.sub(r'jar:file:[^!\s]*!','jar:file:<JAR>!',text)
    for path,name in _named:
        if name: text=re.sub(re.escape(path)+r'(?![\w.-])',name,text)
        else: text=text.replace(path+'/','')
    return text
ent=[]; cur=None
for l in open(src).read().split('\n'):
    if l.startswith('### '): cur=[l[4:],[]]; ent.append(cur)
    elif cur is not None: cur[1].append(l)
item=re.compile(r'^line (\d+), col (\d+) to line (\d+), col (\d+) of module (\S+)$')
res=[]
for root,lines in ent:
    while lines and lines[-1]=='': lines.pop()
    r={'root':root,'clean':lines==['CLEAN'],'diagnostics':[]}
    sev=None; d=None; raw=[]
    for l in lines:
        if l=='CLEAN': continue
        if l.startswith('!! WARNING: The PlusCal algorithm'): r.setdefault('notices',[]).append(l); continue  # a notice of the translator, not a diagnostic of the module
        if l.startswith('Semantic errors') or l.startswith('*** Errors'): sev='error'; d=None; continue
        if l.startswith('Semantic warnings') or l.startswith('*** Warnings'): sev='warning'; d=None; continue
        m=item.match(l)
        if m and sev:
            d={'severity':sev,'module':m.group(5),'place':[int(m.group(i)) for i in (1,2,3,4)],'message':[]}; r['diagnostics'].append(d); continue
        if d is not None: d['message'].append(l)
        else: raw.append(l)
    uniq=[]
    for d in r['diagnostics']:
        d['message']=normalize('\n'.join(d['message']).rstrip('\n'))
        if d not in uniq: uniq.append(d)
    r['diagnostics']=uniq
    if raw: r['unparsed']=normalize('\n'.join(raw)); r['diagnostics']=[]  # a syntax error, a missing module or a crash: no claim about the set
    r['clean']=(not r['diagnostics']) and ('unparsed' not in r)
    res.append(r)
text=json.dumps(res,indent=1,ensure_ascii=False)
left=re.findall(r'(?<![\w<>.])/(?:home|Users|tmp|var|opt|root|mnt|private)/[^\s"\\,]*',text)
if left: sys.exit('tla_roots_to_json.py: absolute path left in the data: '+left[0])
open(out,'w').write(text+'\n')
print('roots',len(res),'clean',sum(r['clean'] for r in res),'with diagnostics',sum(bool(r['diagnostics']) for r in res),'unparsed',sum('unparsed' in r for r in res))
