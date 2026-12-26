use super::*;
use std::io::Write;

fn private_dir() -> tempfile::TempDir {
    let mut dir = tempfile::Builder::new();
    dir.prefix("yulang-cache-");
    #[cfg(unix)]
    dir.permissions(std::os::unix::fs::PermissionsExt::from_mode(0o700));
    dir.tempdir().unwrap()
}

#[test]
fn a_version_change_or_wrong_entry_never_supplies_code() {
    let root = private_dir();
    let path = root.path().join("main.yu");
    let text = "mod data:\n    pub n = 3\nsay: data::n\n";
    fs::write(&path, text).unwrap();
    let slot = Slot::at(root.path(), &path);
    let request = Request {
        path: path.clone(),
        slot,
        text,
    };
    let manifest = Manifest {
        path: path.clone(),
        resolved: path.canonicalize().unwrap(),
        text,
        modules: Vec::new(),
        searches: Vec::new(),
    };
    let mut body = Buffer(VERSION.to_vec());
    postcard::to_io(&manifest, &mut body).unwrap();
    body.write_all(b"code").unwrap();
    assert_eq!(request.matching(&body.0), Some(b"code".as_slice()));
    let other = root.path().join("other.yu");
    fs::write(&other, text).unwrap();
    assert!(manifest.check(&other, text).is_none());
    assert!(manifest.check(&path, "say 42").is_none());
    body.0[VERSION.len() - 1] ^= 1;
    assert!(request.matching(&body.0).is_none());
    assert!(body.write_all(&vec![1; LIMIT]).is_err());
}

#[test]
fn concurrent_initial_writers_publish_complete_generations_under_one_key() {
    let root = private_dir();
    let slot = Slot::at(root.path(), Path::new("one"));
    let start = std::sync::Barrier::new(4);
    std::thread::scope(|scope| {
        let mut writers = Vec::new();
        for v in 1..=4 {
            let slot = &slot;
            let start = &start;
            writers.push(scope.spawn(move || {
                start.wait();
                slot.replace(&[v; 4096])
            }));
        }
        assert!(
            writers
                .into_iter()
                .filter_map(|s| s.join().unwrap())
                .count()
                > 0
        );
    });
    let result = slot.read().unwrap();
    assert_eq!(result.len(), 4096);
    assert!((1..=4).contains(&result[0]));
    assert_eq!(result, vec![result[0]; 4096]);
    let key = root.path().join("yulang/checked/key");
    fs::remove_file(key).unwrap();
    assert!(slot.read().is_none());
    slot.replace(b"new").unwrap();
    assert_eq!(slot.read().unwrap(), b"new");
}

#[cfg(unix)]
#[test]
fn shared_directories_and_symlinked_keys_are_not_trusted() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let root = private_dir();
    let slot = Slot::at(root.path(), Path::new("one"));
    slot.replace(b"old").unwrap();
    fs::set_permissions(root.path(), fs::Permissions::from_mode(0o770)).unwrap();
    assert!(slot.read().is_none() && slot.replace(b"new").is_none());
    fs::set_permissions(root.path(), fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(slot.read().unwrap(), b"old");
    let dir = root.path().join("yulang/checked");
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o750)).unwrap();
    assert!(slot.read().is_none() && slot.replace(b"new").is_none());
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let key = dir.join("key");
    let other = dir.join("other");
    fs::rename(&key, &other).unwrap();
    symlink(&other, key).unwrap();
    assert!(slot.read().is_none() && slot.replace(b"new").is_none());
}
