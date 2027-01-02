import tour from "../../../examples/showcase.yu?raw";
import dice from "../../../examples/playground/dice.yu?raw";
import colon from "../../../examples/playground/colon.yu?raw";
import stringMatch from "../../../examples/playground/string-match.yu?raw";
import config from "../../../examples/playground/config.yu?raw";
import dataMethods from "../../../examples/playground/data-methods.yu?raw";
import observedPca from "../../../examples/bioc/observed_pca.yu?raw";
import yulang2NamedDefaults from "../examples/yulang2-named-defaults.yu?raw";
import yulang2Button from "../examples/yulang2-button.yu?raw";
import localChange from "../../../examples/playground/local-change.yu?raw";
import listUpdate from "../../../examples/playground/list-update.yu?raw";
import subReturn from "../../../examples/playground/sub-return.yu?raw";
import callbackHygiene from "../../../examples/playground/callback-hygiene.yu?raw";
import junction from "../../../examples/playground/junction.yu?raw";
import types from "../../../examples/playground/types.yu?raw";
import console from "../../../examples/playground/console.yu?raw";
import yulang2Effects from "../examples/yulang2-effects.yu?raw";
import listen from "../../../examples/10_effect_handler.yu?raw";
import yulang2TypeMismatch from "../diagnostics/yulang2-type-mismatch.yu?raw";
import yulang2ParameterProvenance from "../diagnostics/yulang2-parameter-provenance.yu?raw";
import yulang2TupleArity from "../diagnostics/yulang2-tuple-arity.yu?raw";
import nondetList from "../../../examples/playground/nondet-list.yu?raw";
import yulang2NondetList from "../examples/yulang2-nondet-list.yu?raw";
import nondetOnce from "../../../examples/playground/nondet-once.yu?raw";
import nondetQueue from "../../../examples/playground/nondet-queue.yu?raw";
import allPaths from "../../../examples/playground/all-paths.yu?raw";
import msplit from "../../../examples/playground/msplit.yu?raw";
import interleave from "../../../examples/playground/interleave.yu?raw";
import fairBind from "../../../examples/playground/fair-bind.yu?raw";

export type Category = "basics" | "data" | "control" | "effects" | "io" | "errors";

export type CategoryFilter = Category | "all";

type Example = {
    label: Record<"ja" | "en", string>;
    category: Category;
    source: string;
    edit?: {
        prefix: string;
        from: string;
        to: string;
        prompt: Record<"ja" | "en", string>;
    };
};

export const examples: Example[] = [
    {
        label: { ja: "ツアー", en: "Tour" }, category: "basics", source: tour,
        edit: {
            prefix: "my c = each b..", from: "15", to: "10",
            prompt: {
                ja: "斜辺 c の上限を 15 から 10 に変えると、どの組が残る？",
                en: "Which triples remain if you lower the limit for c from 15 to 10?",
            },
        },
    },
    {
        label: { ja: "サイコロの和", en: "Two Dice" }, category: "basics", source: dice,
        edit: {
            prefix: "my total = ", from: "7", to: "12",
            prompt: {
                ja: "合計を 7 から 12 に変えると、出目は何通り？",
                en: "How many pairs are left if you change the sum from 7 to 12?",
            },
        },
    },
    {
        label: { ja: "コロンと計算順序", en: "Calls with a Colon" }, category: "basics", source: colon,
        edit: {
            prefix: "my n = ", from: "2", to: "4",
            prompt: {
                ja: "下の行では n + 3 を計算してから 2 倍する。n を 4 に変えて比べよう。",
                en: "In the last line, double: takes all of n + 3. Try n = 4 and compare the results.",
            },
        },
    },
    { label: { ja: "文字列マッチ", en: "String Match" }, category: "control", source: stringMatch },
    { label: { ja: "設定ファイル", en: "Config" }, category: "io", source: config },
    { label: { ja: "データとメソッド", en: "Data & Methods" }, category: "data", source: dataMethods },
    { label: { ja: "欠損補完と主成分分析", en: "PCAtools with Missing Data" }, category: "data", source: observedPca },
    { label: { ja: "名前付き既定値", en: "Named Defaults" }, category: "data", source: yulang2NamedDefaults },
    { label: { ja: "ボタン", en: "Button" }, category: "io", source: yulang2Button },
    { label: { ja: "局所的な変更", en: "Local Change" }, category: "data", source: localChange },
    { label: { ja: "リスト更新", en: "List Update" }, category: "data", source: listUpdate },
    { label: { ja: "sub return", en: "Sub Return" }, category: "control", source: subReturn },
    { label: { ja: "callback 衛生性", en: "Callback Hygiene" }, category: "effects", source: callbackHygiene },
    { label: { ja: "junction", en: "Junction" }, category: "control", source: junction },
    { label: { ja: "型", en: "Types" }, category: "basics", source: types },
    { label: { ja: "console", en: "Console" }, category: "basics", source: console },
    { label: { ja: "effect", en: "Effects" }, category: "effects", source: yulang2Effects },
    { label: { ja: "ログを集める handler", en: "Collecting a Log" }, category: "effects", source: listen },
    { label: { ja: "型の不一致", en: "Type Mismatch" }, category: "errors", source: yulang2TypeMismatch },
    { label: { ja: "引数の由来", en: "Parameter Provenance" }, category: "errors", source: yulang2ParameterProvenance },
    { label: { ja: "タプルの要素数", en: "Tuple Arity" }, category: "errors", source: yulang2TupleArity },
    { label: { ja: "非決定 list", en: "Nondet List" }, category: "effects", source: yulang2NondetList },
    { label: { ja: "非決定 list（明示）", en: "Nondet List (explicit)" }, category: "effects", source: nondetList },
    { label: { ja: "非決定 once", en: "Nondet Once" }, category: "effects", source: nondetQueue },
    { label: { ja: "最初の解（対角探索）", en: "First Answer (diagonal search)" }, category: "effects", source: nondetOnce },
    { label: { ja: "すべての経路", en: "All Paths" }, category: "effects", source: allPaths },
    { label: { ja: "探索の分割", en: "Splitting Search" }, category: "effects", source: msplit },
    { label: { ja: "交互探索", en: "Interleaved Search" }, category: "effects", source: interleave },
    { label: { ja: "公平な探索", en: "Fair Bind" }, category: "effects", source: fairBind },
];
