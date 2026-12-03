/* Canonical local-index models of retained source sections. Komorebi P. */
export const SECTION_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RATIONAL_SECTIONS.md';
export const SECTION_PARENTS=Object.freeze({'fibonacci':'KSEQ-000025','lucas':'KSEQ-000037','pell':'KSEQ-000038','triangular':'KSEQ-000029','square':'KSEQ-000030','cube':'KSEQ-000031','power-two':'KSEQ-000032','power-three':'KSEQ-000033'});
export function sectionId(id){const m=/^KFOR-S-(fibonacci|lucas|pell|triangular|square|cube|power-two|power-three)-(\d{2})-(\d{2})$/.exec(id||'');return !!(m&&+m[2]>=2&&+m[2]<=12&&+m[3]<+m[2]);}
function parameters(p){if(!p||Object.keys(p).sort().join(',')!=='kind,residue,source,stride'||p.kind!=='rational-section'||!Object.hasOwn(SECTION_PARENTS,p.source)||!Number.isSafeInteger(p.stride)||p.stride<2||p.stride>12||!Number.isSafeInteger(p.residue)||p.residue<0||p.residue>=p.stride)throw Error('Choose a complete retained section constructor.');return p;}
function sectionValue(kind,m){
 if(['fibonacci','lucas','pell'].includes(kind)){let a=kind==='lucas'?2n:0n,b=1n;for(let i=0;i<m;i++)[a,b]=[b,(kind==='pell'?2n:1n)*b+a];return a;}
 const n=BigInt(m);if(kind==='triangular')return n*(n+1n)/2n;if(kind==='square')return n*n;if(kind==='cube')return n*n*n;return BigInt(kind==='power-two'?2:3)**n;
}
export function sectionModel(raw){
 const p=parameters(raw),{source:kind,stride:N,residue:j}=p;let q;
 if(['fibonacci','lucas','pell'].includes(kind)){const a=kind==='pell'?2n:1n;let M=[1n,0n,0n,1n];for(let i=0;i<N;i++)M=[a*M[0]+M[1],M[0],a*M[2]+M[3],M[2]];q=[1n,-(M[0]+M[3]),N%2?-1n:1n];}
 else if(['triangular','square','cube'].includes(kind))q=kind==='cube'?[1n,-4n,6n,-4n,1n]:[1n,-3n,3n,-1n];
 else q=[1n,-(BigInt(kind==='power-two'?2:3)**BigInt(N))];
 const order=q.length-1,seeds=Array.from({length:order},(_,n)=>sectionValue(kind,N*n+j)),numerator=seeds.map((_,n)=>q.slice(0,n+1).reduce((s,c,h)=>s+c*seeds[n-h],0n));
 return {p:numerator.map(String),q:q.map(String),seeds:seeds.map(String),homogeneous_start:order};
}
export function validateSectionRecord(entry){
 if(!sectionId(entry?.id)||entry.offset!==0||entry.index_symbol!=='n'||entry.kind!=='classical multisection'||entry.section_model_addition!==true||entry.model_source!==SECTION_SOURCE)throw Error('This is not a retained section model with its source constructor.');
 const p=parameters(entry.construction_parameters),id='KFOR-S-'+p.source+'-'+String(p.stride).padStart(2,'0')+'-'+String(p.residue).padStart(2,'0');
 if(entry.id!==id||entry.source_kind!==p.source||entry.N!==p.stride||entry.j!==p.residue||entry.parent!==SECTION_PARENTS[p.source]||entry.degree!==p.stride+'n+'+p.residue)throw Error('The section identifier, parent and index map disagree.');
 const m=sectionModel(p);for(const key of ['p','q','seeds'])if(JSON.stringify(entry.construction_model?.[key])!==JSON.stringify(m[key]))throw Error('The section model disagrees with its complete constructor.');if(entry.construction_model.homogeneous_start!==m.homogeneous_start)throw Error('The section recurrence start disagrees.');return m;
}
