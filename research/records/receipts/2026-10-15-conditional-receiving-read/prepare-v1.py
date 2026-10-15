from pathlib import Path
import hashlib, io, json, subprocess, tarfile

root=Path(__file__).resolve().parents[4]
p=Path(__file__).resolve().parent
source=p/'source'
base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
tracked=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=root,text=True).splitlines()
prior=json.loads((p.parent/'adaptive-map-native-v4/SOURCE.json').read_text())
names=sorted(set(n for n in tracked if n in prior or n.endswith(('.rs','.toml')) or n in ['Cargo.lock','tools/gate.sh','tools/agent_mailbox.py','docs/THE_MACHINE.md','research/records/receipts/source-observer-20261007/affine-witness.tsv']))
owned=[
 'crates/holonics/src/hnn/receiving.rs',
 'crates/holonics/src/hnn/receiving/conditional.rs',
 'crates/holonics/src/hnn/receiving/conditional/tests.rs',
 'crates/holonics/src/hnn/reference.rs',
 'crates/holonics/src/hnn/reference/generation.rs',
 'crates/holonics/src/hnn/reference/generation/stream.rs',
 'crates/holonics/src/hnn/reference/generation/conditional.rs',
 'crates/holonics/tests/joint_section_generation.rs',
 'crates/holonics/tests/conditional_receiving_release.rs',
 'crates/holonics/examples/athena_precision_stream.rs',
]
assert not source.exists()
source.mkdir()
archive=subprocess.check_output(['git','archive',base,*names],cwd=root)
with tarfile.open(fileobj=io.BytesIO(archive)) as t:
 t.extractall(source,filter='data')
for name in owned:
 out=source/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes((root/name).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
manifest={n:sha((source/n).read_bytes()) for n in sorted(set(names+owned))}
(p/'SOURCE.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
(p/'OWNED_SOURCE.json').write_text(json.dumps({n:manifest[n] for n in owned},sort_keys=True,indent=2)+'\n')
commands=[
 ['cargo','test','--locked','--offline','-p','holonics','--lib','hnn::receiving::conditional::tests','--','--test-threads=2','--nocapture'],
 ['cargo','test','--locked','--offline','-p','holonics','--lib','hnn::reference::generation::conditional::tests','--','--test-threads=2','--nocapture'],
 ['cargo','test','--locked','--offline','-p','holonics','--test','conditional_receiving_release','--','--test-threads=2','--nocapture'],
 ['cargo','test','--locked','--offline','-p','holonics','--test','joint_section_generation','--','--test-threads=2','--nocapture'],
 ['cargo','build','--locked','--offline','-p','holonics','--example','athena_precision_stream'],
]
config={
 'base':base,'source':str(source),'source_manifest_sha256':sha((p/'SOURCE.json').read_bytes()),
 'inventory_entries':len(manifest),'inventory_scope':'tracked public compiler/support inventory, not a claim every inventoried file is compiled',
 'owned_paths':owned,'target':str(p.parent/'checkpoint-control-v3/target'),
 'threads':2,'cpu_affinity':[0,1],'reservation_bytes':4*1024**3,'address_space_bytes':8*1024**3,
 'deadline_seconds':180,
 'concurrency_admission':{'including_own_bytes':8*1024**3,'actual_other_native_demand_bytes':4*1024**3,'evidence':'separate aeon cost worker proposes CPU2 affinity2,3 resident4GiB; our CPU2 affinity0,1 resident4GiB; no shared target or mutable source. Admit sum before launch, not phantom third reservations.'},
 'projection':'Fixed provisional180s for one changed library build, five numerical receiving controls, two branch/count controls, two public actual-return controls, six affected generation controls and example build. Largest own earlier numerical build+14controls59895567374ns; same-sized largest measured native peak3150492KiB supports4GiB resident/8GiB perchildAS. New conditional branches are bounded finite law-fixture workload, no full corpus or device work. Compile cost is included; no setup-free runtime claim. Serial commands share source and owned warm target; no limits raised.',
 'environment':{'CARGO_BUILD_JOBS':'2','RAYON_NUM_THREADS':'2','RUST_BACKTRACE':'1','CARGO_PROFILE_DEV_DEBUG':'0','CARGO_PROFILE_TEST_DEBUG':'0','CARGO_INCREMENTAL':'0'},
 'commands':commands,
 'scope':'new shared conditional receiving read and exact public scored-return/generation consumer controls; no real-data diagnostic runtime, Gate, whole-library, global-MAP or useful-output grade'
}
(p/'CONFIG.json').write_text(json.dumps(config,indent=2)+'\n')
print(json.dumps({'base':base,'source_sha256':config['source_manifest_sha256'],'inventory':len(manifest),'owned':len(owned)}))
