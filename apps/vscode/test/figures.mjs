import {mkdtempSync, writeFileSync, rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";

export const teal = Buffer.from("iVBORw0KGgoAAAANSUhEUgAAAAMAAAABCAIAAACUgoPjAAAADUlEQVR4nGMQmFYGQQAPfANVVTneEQAAAABJRU5ErkJggg==","base64");
export const red = Buffer.from("iVBORw0KGgoAAAANSUhEUgAAAAMAAAABCAIAAACUgoPjAAAADUlEQVR4nGN4ae4AQQAWpQQhxyeALAAAAABJRU5ErkJggg==","base64");

export function manuscript() {
    const dir = mkdtempSync(join(tmpdir(),"yumark-figures-"));
    const file = join(dir,"図 1.png");
    writeFileSync(file,teal);
    return {dir,file,dispose:()=>rmSync(dir,{recursive:true,force:true})};
}
export const slide = String.raw`use std::mark::format::*
use std::mark::beamer::*

write_screen 498.897638 280.629921 498 280 11 25 25 4 manuscript::get()

...

\slide[Figure]{
\place(x=84, y=66, width=243, height=148, wrap=false){\image("図 1.png")}
}
`;
