import csv, hashlib, json, math, re, tarfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

JOB=Path(__file__).parent
OUT=JOB/'results'
OUT.mkdir(mode=0o700,exist_ok=True)
with tarfile.open(JOB/'results.tar.gz') as archive:
    for member in archive.getmembers():
        assert not Path(member.name).is_absolute() and '..' not in Path(member.name).parts
        assert member.isfile() or member.isdir()
    archive.extractall(OUT,filter='data')

remote=json.loads((OUT/'REMOTE_RECEIPT.json').read_text())
supervisor=json.loads((JOB/'SUPERVISOR_RECEIPT.json').read_text())
groups=defaultdict(dict)
cases=[]
for path in sorted(OUT.glob('*/SUMMARY.json')):
    summary=json.loads(path.read_text())
    if summary.get('cases'):assert summary.get('source_binary_unchanged')
    for case in summary['cases']:
        if not case.get('profile'):continue
        assert case['exit']==0
        local_endpoint=path.parent/Path(case['endpoint_path']).name
        assert hashlib.sha256(local_endpoint.read_bytes()).hexdigest()==case['endpoint_sha256']
        case['local_endpoint']=str(local_endpoint)
        case['group']=path.parent.name
        cases.append(case)
        if not case.get('detail'):
            key=(case['members'],case['hops'],case['width'],case.get('repetition',0))
            assert case['arm'] not in groups[key]
            groups[key][case['arm']]=case

matched=[]
for key,arms in sorted(groups.items()):
    if set(arms)!={'host','single','cohort'}:continue
    images=[Path(arms[a]['local_endpoint']).read_bytes() for a in ['host','single','cohort']]
    assert images[0]==images[1]==images[2]
    m,h,w,rep=key
    row={'members':m,'hops':h,'width':w,'repetition':rep,'parameters':arms['host']['profile']['parameters'],
         'states':arms['host']['profile']['states'],'raw_endpoint_parity':True,
         'endpoint_bytes':len(images[0]),'endpoint_sha256':hashlib.sha256(images[0]).hexdigest(),'arms':{}}
    for arm,case in arms.items():
        profile=case['profile']
        parts=[profile[k] for k in ['setup_ns','fork_ns','card_open_ns','consumer_ns','card_free_ns']]
        assert sum(parts)==profile['inclusive_ns']
        row['arms'][arm]={'inclusive_parts_ns':parts,'inclusive_ns':profile['inclusive_ns'],
                         'consumer_ns':profile['consumer_ns'],'cold_ns':profile['cold_ns'],'warm_ns':profile['warm_ns'],'hop_times_ns':profile['hop_times_ns'],
                         'whole_process_peak_RSS_bytes':case['whole_process_peak_RSS_bytes'],'preformat_VmHWM_bytes':profile['VmHWM_bytes'],
                         'device_observed_live_delta_bytes':profile.get('device_observed_live_delta_bytes'),
                         'device_counters':profile.get('device_counters'),'device_stages':profile.get('device_stages'),
                         'process_wall_ns':case['wall_ns'],'source_group':case['group']}
    row['cohort_vs_single_inclusive_ratio']=[Fraction(arms['cohort']['profile']['inclusive_ns'],arms['single']['profile']['inclusive_ns']).numerator,
                                           Fraction(arms['cohort']['profile']['inclusive_ns'],arms['single']['profile']['inclusive_ns']).denominator]
    row['cohort_vs_host_inclusive_ratio']=[Fraction(arms['cohort']['profile']['inclusive_ns'],arms['host']['profile']['inclusive_ns']).numerator,
                                         Fraction(arms['cohort']['profile']['inclusive_ns'],arms['host']['profile']['inclusive_ns']).denominator]
    matched.append(row)

curves=[]
points=defaultdict(list)
for row in matched:points[(row['members'],row['hops'],row['width'])].append(row)
for key,rows in sorted(points.items()):
    m,h,w=key
    series={arm:[r['arms'][arm]['inclusive_ns'] for r in sorted(rows,key=lambda r:r['repetition'])] for arm in ['host','single','cohort']}
    enclosed={a:[min(values)//1000000,(max(values)+999999)//1000000] for a,values in series.items()}
    curves.append({'members':m,'hops':h,'width':w,'repetitions':len(rows),'inclusive_ns_series':series,
                   'inclusive_millisecond_enclosures':enclosed,
                   'cohort_below_single_each_reading':all(r['arms']['cohort']['inclusive_ns']<r['arms']['single']['inclusive_ns'] for r in rows),
                   'cohort_below_host_each_reading':all(r['arms']['cohort']['inclusive_ns']<r['arms']['host']['inclusive_ns'] for r in rows)})

first=json.loads(Path('/home/b/Workspaces/holonics/.local/colab-cohort-cost-20261014-0537/first-attempt/SUPERVISOR_RECEIPT.json').read_text())
prior_recovery=json.loads(Path('/home/b/Workspaces/holonics/.local/colab-cohort-cost-20261014-0537/recovery-v2/SUPERVISOR_RECEIPT.json').read_text())
admission=json.loads((JOB/'ADMISSION.json').read_text())
preflights={p.parent.name:json.loads(p.read_text()) for p in OUT.glob('*/DEPENDENCY_PREFLIGHT.json')}
retained_binary=OUT/'benchmark.bin'
if retained_binary.is_file():assert hashlib.sha256(retained_binary.read_bytes()).hexdigest()==remote.get('binary_sha256')
cumulative_nominal=Fraction(*supervisor['prior_attempt_nominal_units'])+Fraction(supervisor.get('wall_ns',0)*77,50*3600000000000)
report={'source_manifest_sha256':remote.get('source_manifest_sha256'),'binary_sha256':remote.get('binary_sha256'),
        'gpu_census':remote.get('gpu_census'),'rust_version':remote.get('rust_version'),'cuda_compiler':remote.get('cuda_compiler'),
        'binary_profile':remote.get('binary_profile'),'source_unchanged':remote.get('source_unchanged'),
        'binary_unchanged':remote.get('binary_unchanged'),'remote_complete':remote.get('complete'),
        'matched_repetition_groups':len(matched),'primary_cases':sum(len(arms) for arms in groups.values()),
        'attribution_cases':sum(bool(c.get('detail')) for c in cases),'matched':matched,'curve':curves,
        'deallocation_verified':supervisor.get('deallocation_verified'),'metered_units_delta_at_cleanup':supervisor.get('metered_unit_delta'),
        'metering_may_lag':True,'cumulative_nominal_upper_units':[cumulative_nominal.numerator,cumulative_nominal.denominator],
        'original_absolute_deadline_utc_ns':supervisor['original_attempts_absolute_deadline_utc_ns'],
        'prior_recovery':{'primary_cases':12,'attribution_cases':2,'deallocation_verified':prior_recovery.get('deallocation_verified'),'wall_ns':prior_recovery.get('wall_ns')},
        'new_phase_deadline_utc_ns':supervisor['fixed_new_phase_deadline_utc_ns'],
        'cumulative_supervisor_wall_ns':supervisor['prior_supervisor_wall_ns']+supervisor.get('wall_ns',0),
        'remaining_lifetime_ns_after_phase':1800000000000-supervisor['prior_supervisor_wall_ns']-supervisor.get('wall_ns',0),
        'admission':admission,
        'first_attempt':{'numerical_cases':0,'deallocation_verified':first.get('deallocation_verified'),'wall_ns':first.get('wall_ns'),'failure':'GNU time absent before cases'},
        'dependency_preflight':preflights,'retained_binary_verified':retained_binary.is_file(),
        'supervisor_wall_ns':supervisor.get('wall_ns'),'not_admitted':remote.get('not_admitted',[]),
        'limitation':'new accepted sharing source within-VM fixed-law benchmark; two readings, distinct old-source VM/cache state; no local-GPU comparison or learning/usefulness claim; detail synchronization excluded from primary curve; device live delta is not transient peak'}
(JOB/'BENCHMARK_RESULT.json').write_text(json.dumps(report,indent=2)+'\n')
with (JOB/'TIMINGS.csv').open('w',newline='') as file:
    writer=csv.writer(file)
    writer.writerow(['members','hops','width','repetition','arm','setup_ns','fork_ns','card_open_ns','consumer_ns','card_free_ns','inclusive_ns','cold_ns','warm_ns','preformat_VmHWM_bytes','whole_process_peak_RSS_bytes','device_observed_live_delta_bytes'])
    for row in matched:
        for arm,reading in row['arms'].items():
            writer.writerow([row['members'],row['hops'],row['width'],row['repetition'],arm,*reading['inclusive_parts_ns'],reading['inclusive_ns'],reading['cold_ns'],reading['warm_ns'],reading['preformat_VmHWM_bytes'],reading['whole_process_peak_RSS_bytes'],reading['device_observed_live_delta_bytes']])
print(json.dumps({k:report[k] for k in ['remote_complete','matched_repetition_groups','primary_cases','attribution_cases','source_unchanged','binary_unchanged','deallocation_verified']},indent=2))
print(json.dumps(curves,indent=2))
