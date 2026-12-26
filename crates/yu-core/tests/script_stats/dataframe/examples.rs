use super::execute;

fn check_csv(program: &str, expected: &str) {
    let mut output = Vec::new();
    execute(program, &mut output).unwrap();
    assert_eq!(String::from_utf8(output).unwrap(), expected);
}

#[test]
fn free_items_short_stock_and_unknown_charges_are_distinct() {
    check_csv(
        include_str!("../../../../../examples/stats/derived_columns.yu"),
        r#""item","status","charge"
"A","出荷","360"
"B","出荷","0"
"C","出荷","160"
"D","不足","0"
"E","",""
"F","出荷",""
"#,
    );
}

#[test]
fn only_an_isolated_gap_with_two_observed_neighbours_is_interpolated() {
    check_csv(
        include_str!("../../../../../examples/stats/isolated_gaps.yu"),
        r#""minute","value","filled"
"0","",""
"1","8.0","8.0"
"2","","6.5"
"3","5.0","5.0"
"4","0.0","0.0"
"5","7.0","7.0"
"6","",""
"7","",""
"8","9.0","9.0"
"9","",""
"#,
    );
}

#[test]
fn a_gap_in_dates_excludes_the_interval_but_a_missing_reading_keeps_both_dates() {
    check_csv(
        include_str!("../../../../../examples/stats/meter_readings.yu"),
        r#""meter","day","total","used"
"B","2","24","4"
"A","2","104","4"
"A","3","109","5"
"A","4","",""
"A","5","123",""
"B","5","40","2"
"#,
    );
}

#[test]
fn repeated_states_extend_the_interval_and_final_durations_are_unknown() {
    check_csv(
        include_str!("../../../../../examples/stats/state_changes.yu"),
        r#""machine","minute","state","duration","next_state"
"A","0","停止","2","運転"
"B","1","停止","4","運転"
"A","2","運転","4","停止"
"B","5","運転","3","停止"
"A","6","停止","",""
"B","8","停止","",""
"#,
    );
}

#[test]
fn separate_runs_keep_all_missing_production_distinct_from_zero() {
    check_csv(
        include_str!("../../../../../examples/stats/state_runs.yu"),
        r#""machine","minute","state","n","missing","sum"
"A","0","停止","2","0","0"
"B","0","運転","2","0","10"
"A","2","運転","1","1","5"
"B","2","停止","1","0","0"
"B","3","運転","0","2",""
"A","4","停止","1","0","0"
"#,
    );
}

#[test]
fn both_an_unobserved_day_and_a_dry_day_break_a_rainy_spell() {
    check_csv(
        include_str!("../../../../../examples/stats/rainy_days.yu"),
        r#""day","mm","rainy_day","total_mm","mean_mm"
"2","2","1","2","2.0"
"3","4","2","6","3.0"
"5","8","1","8","8.0"
"7","1","1","1","1.0"
"8","3","2","4","2.0"
"9","5","3","9","3.0"
"#,
    );
}

#[test]
fn thirty_minutes_stays_in_the_same_visit_but_thirty_one_starts_the_next() {
    check_csv(
        include_str!("../../../../../examples/stats/sessions.yu"),
        r#""user","minute","events","spent"
"A","10","2","30"
"B","32","2","20"
"A","47","2","20"
"B","70","2","45"
"A","80","1","0"
"#,
    );
}

#[test]
fn unused_capacity_expires_while_the_peak_survives_an_empty_queue() {
    check_csv(
        include_str!("../../../../../examples/stats/queue_lengths.yu"),
        r#""desk","arrivals","capacity","waiting","peak"
"A","2","4","0","0"
"B","5","3","2","2"
"A","5","2","3","3"
"B","0","1","1","2"
"A","1","2","2","3"
"B","4","2","3","3"
"A","0","4","0","3"
"B","2","1","4","4"
"#,
    );
}
