import type { Graph, Model } from '../src/types';

const variables = ['stage', 'origin', 'rush', 'queue', 'accepted'];
const stages = ['Idle', 'Busy', 'Done'];
export const pipelineModel: Model = {
  state:variables.map((name,i)=>({name,type:['Stage','Origin','Bool','Queue','Bool'][i]})),
  actions:[
    {name:'start',reads:['stage','origin','rush'],writes:['stage','queue'],card:[]},
    {name:'finish',reads:['stage','queue','origin'],writes:['stage','accepted'],card:[]}
  ],
  properties:[{kind:'invariant',name:'safe',reads:['accepted']}],
  machines:[{
    state:'stage',kind:'enum',enum:'Stage',
    nodes:stages.map((name,i)=>({name,kind:'variant',initial:i===0})),
    edges:['start','finish'].map((action,i)=>({action,from:stages[i],to:{kind:'state',name:stages[i+1]}})),
  }],
};

// Both origins can take the same queue, but only Local is accepted.
const starts=[[0,0],[0,1],[1,1]];
export const pipelineGraph:Graph={
  variables,
  paths:variables.map((_,variable)=>({variable,steps:[]})),
  values:[stages,['Local','Remote'],[false,true],['Regular','Priority'],[false,true]],
  states:starts.flatMap(([origin,rush])=>[[0,origin,rush,0,0],[1,origin,rush,rush,0],[2,origin,rush,rush,1-origin]]),
  initial:[0,3,6],
  actions:[{action:'start',line:1},{action:'finish',line:2}],
  edges:[0,3,6].flatMap(i=>[i,i+1,0,i+1,i+2,1]),
};
