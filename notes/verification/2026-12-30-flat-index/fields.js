"use strict";
function sum() {
    const items = [];
    for (let i=0; i<1536; i++)
        items.push({position:[i,i+1],key:i+1,name:"a",more:[i,i+2,i,i+3],tail:[i,i+4,i,i+5]});
    let total = 0;
    for (let turn=0; turn<32; turn++)
        for (let i=0; i<items.length; i++)
            total += items[i].key;
    return total;
}
for (let trial=0;trial<=15;trial++) {
    const start = process.hrtime.bigint();
    const v = sum();
    const ns = process.hrtime.bigint()-start;
    console.log([trial,ns,v].join("\t"));
}
