import subprocess,time
commands=[['cargo','test','-p','holonics','--lib','named_blind_recording_keeps_rich_columns_and_later_actual_joint_return','--','--nocapture','--test-threads=4'],['bash','tools/gate.sh'],['cargo','test','-p','holonics','--test','recorded_input','--','--nocapture','--test-threads=4']]
for c in commands:
 s=time.monotonic_ns();print("stage start "+" ".join(c),flush=True);r=subprocess.call(c);print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r:raise SystemExit(r)
