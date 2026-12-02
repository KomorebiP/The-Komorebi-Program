import test from 'node:test';import assert from 'node:assert/strict';
import {CHANNEL_DEFAULT,channelConfig,channelValues,channelConnection,channelPreset} from '../website/assets/sequence-recurrence-channels-core.mjs';
import {authoredConfig,authoredWindow} from '../website/assets/sequence-authored-core.mjs';
test('d=1 geometric channel transform has a closed independent value',()=>{
 const c={kind:'recurrence',d:1,r:-2,q:3,u:2,v:0,weights:[2],alpha:[1],beta:[2]};
 assert.deepEqual(channelValues(c,128).values,Array.from({length:128},(_,n)=>2n*8n**BigInt(n)));
 assert.deepEqual(authoredConfig(c),c);
});
test('zero q retains seed transients and zero recurrence includes n=0',()=>{
 const c={...CHANNEL_DEFAULT,d:3,r:2,q:0,weights:[1,2,3],alpha:[1,2,3],beta:[0,0,0]};
 assert.deepEqual(channelValues(c,128).values,Array.from({length:128},(_,n)=>(-2n)**BigInt(n)+(n?4n*BigInt(n)*(-2n)**BigInt(n-1):0n)+(n>1?9n*BigInt(n*(n-1)/2)*(-2n)**BigInt(n-2):0n)));
 assert.equal(authoredWindow(c,127,1).terms.length,1);
});
test('channel grammar rejects malformed and oversized state',()=>{
 for(const patch of [{d:0},{d:9},{r:13},{u:1.2},{v:true},{alpha:[1]},{beta:['1.0','2']},{weights:[1,13]},{extra:'untrusted'}])assert.throws(()=>channelConfig({...CHANNEL_DEFAULT,...patch}));
 for(const total of [0,129,1.5,true])assert.throws(()=>channelValues(CHANNEL_DEFAULT,total));
 assert.throws(()=>authoredWindow(CHANNEL_DEFAULT,127,2));
 assert.equal(channelPreset({id:'SFA11-RC-01',source_example:2,recurrence_channel_addition:true}),null);
});
test('shift connections require every fixed channel parameter to agree',()=>{
 const b={...CHANNEL_DEFAULT,r:2};assert.ok(channelConnection(CHANNEL_DEFAULT,b,-2));
 assert.ok(channelConnection(b,CHANNEL_DEFAULT,2));assert.equal(channelConnection(CHANNEL_DEFAULT,b,2),false);
 assert.equal(channelConnection(CHANNEL_DEFAULT,{...b,u:2},-2),false);
});
