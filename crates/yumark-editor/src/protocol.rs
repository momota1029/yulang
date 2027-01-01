//! The JSON line protocol of yumark_canvas. A client can discover the
//! protocol without opening a document or linking a compiler or renderer.
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

pub const VERSION: u32 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Feature {
    Latex,
    LatexLabels,
    PdfImages,
    Reveal,
    Draft,
    Place,
    RequestId,
    Navigation,
    #[serde(other)]
    Unknown,
}

pub const FEATURES: &[Feature] = &[
    Feature::Latex,
    Feature::LatexLabels,
    Feature::PdfImages,
    Feature::Reveal,
    Feature::Draft,
    Feature::Place,
    Feature::RequestId,
    Feature::Navigation,
];

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Hello {
    pub version: u32,
    pub features: Vec<Feature>,
}

impl Hello {
    pub fn current() -> Self {
        Self {
            version: VERSION,
            features: FEATURES.to_vec(),
        }
    }

    pub fn supports(&self, feature: Feature) -> bool {
        self.version == VERSION && feature != Feature::Unknown && self.features.contains(&feature)
    }
}

/// The range of one embedding in the named input buffer, in UTF-8 bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reveal {
    pub file: String,
    pub start: usize,
    pub end: usize,
}

/// A new build gets a fresh revision, even when only the reveal range
/// changes. Draft and Place refer to that build without advancing it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "lowercase")]
pub enum Request {
    Hello,
    Build {
        revision: u64,
        changes: HashMap<String, Option<Arc<str>>>,
        english: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        reveal: Option<Reveal>,
    },
    View {
        revision: u64,
        first: usize,
        end: usize,
        base: Option<u64>,
        #[serde(default, skip_serializing_if = "is_false")]
        reset: bool,
    },
    /// Query links without fetching the rendered pages or touching outline caches.
    Navigation {
        revision: u64,
        first: usize,
        end: usize,
    },
    Locate {
        revision: u64,
        file: String,
        offset: usize,
    },
    Draft {
        revision: u64,
        text: String,
        page: usize,
    },
    Place {
        revision: u64,
        panel: usize,
        x: u32,
        y: u32,
    },
    /// Returns LaTeX source and the distinct figure buffer names for
    /// the accepted revision. The worker never reads attachments by path.
    Latex {
        revision: u64,
        /// Optional (Yumark target, original TeX key) pairs from the source map.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        labels: Vec<(String, String)>,
        /// Extra (alias, primary key) pairs. A source can have several
        /// names for the same numbered object.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        label_aliases: Vec<(String, String)>,
    },
    Pdf {
        revision: u64,
    },
    /// Retry a PDF that returned required_images, using standard base64
    /// for exactly those PNG/JPEG buffers. No filesystem access by name.
    #[serde(rename = "pdf_with_images")]
    PdfWithImages {
        revision: u64,
        images: HashMap<String, String>,
    },
}

fn is_false(value: &bool) -> bool {
    !value
}

impl Request {
    pub fn revision(&self) -> Option<u64> {
        match *self {
            Self::Hello => None,
            Self::Build { revision, .. }
            | Self::View { revision, .. }
            | Self::Navigation { revision, .. }
            | Self::Locate { revision, .. }
            | Self::Draft { revision, .. }
            | Self::Place { revision, .. }
            | Self::Latex { revision, .. }
            | Self::Pdf { revision }
            | Self::PdfWithImages { revision, .. } => Some(revision),
        }
    }

    pub fn with_id(self, request_id: u64) -> Tagged {
        Tagged {
            request: self,
            request_id: Some(request_id),
        }
    }
}

/// With a request ID, the server echoes the ID and source revision at
/// the top level on both success and failure. Plain requests still work.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Tagged {
    #[serde(flatten)]
    pub request: Request,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub request_id: Option<u64>,
}

impl Tagged {
    pub fn header(&self) -> Option<Header> {
        Some(Header {
            revision: self.request.revision()?,
            request_id: self.request_id?,
        })
    }
}

/// Match both fields against the outstanding request before painting.
/// Draft and Place share one increasing request ID sequence per revision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Header {
    pub revision: u64,
    pub request_id: u64,
}
