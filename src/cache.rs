/// Content-Addressed Proof Cache (`.aegis_proof_cache`).
/// Caches independently-verified `KernelVerdict` entries keyed by
/// `(KERNEL_VERSION, fn_name, semantic_hash)` so unchanged functions across
/// builds reuse their kernel certificate hashes in O(1) without re-proving.
use crate::kernel::{KernelVerdict, KERNEL_VERSION};
use crate::span::JsonValue;
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

const CACHE_FORMAT_VERSION: &str = "v1";

#[derive(Debug, Clone)]
pub struct CachedProofEntry {
    pub fn_name: String,
    pub semantic_hash: String,
    pub checked_obligations: usize,
    pub certificate_hash: String,
}

#[derive(Debug, Clone, Default)]
pub struct ProofCache {
    entries: BTreeMap<String, CachedProofEntry>,
}

impl ProofCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn default_path() -> PathBuf {
        PathBuf::from(".aegis_proof_cache")
    }

    fn key(fn_name: &str, semantic_hash: &str) -> String {
        format!("{}::{}", fn_name, semantic_hash)
    }

    pub fn load(path: &Path) -> Self {
        let mut cache = Self::new();
        let Ok(text) = fs::read_to_string(path) else {
            return cache;
        };
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let parts: Vec<&str> = line.split('\t').collect();
            if parts.len() != 6 {
                continue;
            }
            if parts[0] != CACHE_FORMAT_VERSION || parts[1] != KERNEL_VERSION {
                continue;
            }
            let Ok(checked) = parts[4].parse::<usize>() else {
                continue;
            };
            let entry = CachedProofEntry {
                fn_name: parts[2].to_string(),
                semantic_hash: parts[3].to_string(),
                checked_obligations: checked,
                certificate_hash: parts[5].to_string(),
            };
            cache
                .entries
                .insert(Self::key(&entry.fn_name, &entry.semantic_hash), entry);
        }
        cache
    }

    pub fn save(&self, path: &Path) -> io::Result<()> {
        let mut out = String::new();
        out.push_str("# Aegis Content-Addressed Proof Cache (format=v1)\n");
        for entry in self.entries.values() {
            out.push_str(&format!(
                "{}\t{}\t{}\t{}\t{}\t{}\n",
                CACHE_FORMAT_VERSION,
                KERNEL_VERSION,
                entry.fn_name,
                entry.semantic_hash,
                entry.checked_obligations,
                entry.certificate_hash
            ));
        }
        fs::write(path, out)
    }

    pub fn lookup(&self, fn_name: &str, semantic_hash: &str) -> Option<KernelVerdict> {
        let e = self.entries.get(&Self::key(fn_name, semantic_hash))?;
        Some(KernelVerdict {
            fn_name: e.fn_name.clone(),
            valid: true,
            checked_obligations: e.checked_obligations,
            failed_obligation: None,
            certificate_hash: e.certificate_hash.clone(),
        })
    }

    pub fn store(&mut self, semantic_hash: &str, verdict: &KernelVerdict) {
        if !verdict.valid {
            return;
        }
        let entry = CachedProofEntry {
            fn_name: verdict.fn_name.clone(),
            semantic_hash: semantic_hash.to_string(),
            checked_obligations: verdict.checked_obligations,
            certificate_hash: verdict.certificate_hash.clone(),
        };
        self.entries
            .insert(Self::key(&entry.fn_name, &entry.semantic_hash), entry);
    }

    pub fn clear(path: &Path) -> io::Result<()> {
        if path.exists() {
            fs::remove_file(path)?;
        }
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("kernel_version".into(), JsonValue::Str(KERNEL_VERSION.into()));
        m.insert("cached_proofs".into(), JsonValue::Int(self.entries.len() as i64));
        let mut arr = Vec::new();
        for e in self.entries.values() {
            let mut em = BTreeMap::new();
            em.insert("function".into(), JsonValue::Str(e.fn_name.clone()));
            em.insert("semantic_hash".into(), JsonValue::Str(e.semantic_hash.clone()));
            em.insert(
                "checked_obligations".into(),
                JsonValue::Int(e.checked_obligations as i64),
            );
            em.insert(
                "certificate_hash".into(),
                JsonValue::Str(e.certificate_hash.clone()),
            );
            arr.push(JsonValue::Obj(em));
        }
        m.insert("entries".into(), JsonValue::Arr(arr));
        JsonValue::Obj(m)
    }
}
