from pathlib import Path
import json,subprocess,time,os,hashlib,re,sys
run=Path(sys.argv[1]).resolve();source=run/'source';part=run/'affected';assert not part.exists();part.mkdir();manifest=json.loads((run/'SOURCE.json').read_text());assert all(hashlib.sha256((source/n).read_bytes()).hexdigest()==h for n,h in manifest.items());assert json.loads((run/'RESULT.json').read_text())['complete']
base=['cargo','test','--locked','--offline','-p','holonics'];commands=[
('recorded_pending',base+['--lib','hnn::tests::recording::a_held_recording_refuses_the_consumers_without_its_transport']),
('consolidating_staged',base+['--lib','held_publication_cold_continues_and_cannot_reuse_its_interval']),
('partial_return_cold',base+['--test','joint_section_return','an_actual_section_acknowledges_its_prefix_and_cannot_compare_or_replay_it']),
('joint_action_staged',base+['--test','joint_section_generation','actual_public_passage_and_return_produce_a_native_joint_action']),
('joint_emission_pending',base+['--test','joint_section_generation','a_supported_complete_cold_restore_preserves_the_whole_family_before_generation']),
('generated_checkpoint',base+['--test','joint_stream_checkpoint','a_generated_full_learning_checkpoint_keeps_the_next_native_future_and_its_own_authority']),
('construction_pending_staged',base+['--test','reached_mode_construction','construction_captures_current_requests_and_refuses_corruption_or_conflicting_bases'])]
plan=dict(fixed_deadline_seconds=240,projection_ns=210000000000,reservation_bytes=4294967296,cpus=[14,15,16,17],cargo_jobs=2,rayon_threads=4,basis='Affected existing assertions changed because legitimate pending/staged current is now capturable. Seven selected controls, 30s upper per control including missing test-target compilation (own native build37s amortized already cached from same-source core; prior mode target3675335904ns; actual situated four25522530137ns). Fixed count7*30s=210s under240s guard. Stop on error/projection overrun; no fullsuite/primary/device. Same complete source519 pin, no changes or aggregate Gate replay.',commands=commands);(part/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
root=Path('/home/b/Workspaces/holonics/.local/wt/canonical');env=dict(os.environ,CARGO_BUILD_JOBS='2',RAYON_NUM_THREADS='4',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0',CARGO_NET_OFFLINE='true',CARGO_TARGET_DIR=str(root/'.local/cuda-response-13dca/coherent-union/candidate-v2/target'))
start=time.monotonic_ns();events=[]
for phase,command in commands:
 remaining=(plan['fixed_deadline_seconds']*10**9-(time.monotonic_ns()-start))/10**9
 if remaining<=0:break
 before=time.monotonic_ns();log=part/(phase+'.log');command+=['--','--test-threads=2'];print(json.dumps(dict(event='start',phase=phase)),flush=True)
 with log.open('w') as out:
  child=subprocess.Popen(['timeout','--kill-after=5',str(remaining)+'s','taskset','-c','14-17',*command],cwd=source,env=env,stdout=out,stderr=subprocess.STDOUT);_,status,usage=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
 wall=time.monotonic_ns()-before;counts=[int(n) for n in re.findall(r'test result: ok\. (\d+) passed;',log.read_text())];event=dict(phase=phase,command=command,exit=child.returncode,wall_ns=wall,peak_child_KiB=usage.ru_maxrss,passed_groups=counts,log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
 if not any(counts):event['refusal']='selected control must execute'
 if wall>30000000000:event['refusal']='measured unit exceeded fixed30s upper; projection incomplete'
 events.append(event);(part/'PROGRESS.json').write_text(json.dumps(events,indent=2)+'\n');print(json.dumps(event),flush=True)
 if child.returncode or 'refusal'in event:break
changed=[n for n,h in manifest.items() if hashlib.sha256((source/n).read_bytes()).hexdigest()!=h];result=dict(complete=len(events)==len(commands) and all(e['exit']==0 and 'refusal'not in e for e in events) and not changed,events=events,wall_ns=time.monotonic_ns()-start,peak_child_KiB=max(e['peak_child_KiB'] for e in events),source_sha256=hashlib.sha256((run/'SOURCE.json').read_bytes()).hexdigest(),source_changed=changed,projection_ns=plan['projection_ns'],fixed_deadline_seconds=240);(part/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
subprocess.run(['python3',str(root/'tools/agent_mailbox.py'),'send','--agent','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--to','task01a13dca-b2df-7257-a905-3fb48ab0f00a','--topic','capture-affected-existing-controls-terminal','--body',str(part/'RESULT.json')+' complete='+str(result['complete'])],stdout=subprocess.DEVNULL);sys.exit(0 if result['complete'] else 1)
