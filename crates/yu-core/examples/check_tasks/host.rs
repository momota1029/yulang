//! A single-owner mock for the proposed host protocol. Notifications carry
//! a fresh resource. Only the owner can dispatch or discard a resumption.
use std::{
    cell::RefCell,
    collections::{HashMap, VecDeque},
    rc::Rc,
};

#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub struct Ticket {
    pub owner: usize,
    pub slot: usize,
    pub generation: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Parent,
    Child(Ticket),
    Reply(Ticket),
}

#[derive(Default)]
pub struct Log {
    pub resumes: Vec<Ticket>,
    pub writes: Vec<Ticket>,
    pub released: Vec<Kind>,
    acquired: usize,
}

type Audit = Rc<RefCell<Log>>;

struct Resource(Kind, Audit);

impl Resource {
    fn acquire(kind: Kind, log: &Audit) -> Self {
        log.borrow_mut().acquired += 1;
        Self(kind, log.clone())
    }
}

impl Drop for Resource {
    fn drop(&mut self) {
        self.1.borrow_mut().released.push(self.0);
    }
}

// The continuation returns the pending write-back, not its effect.
type Write = Box<dyn FnOnce()>;
type Resume = Box<dyn FnOnce() -> Write>;

struct Child {
    _lease: Resource,
    resume: Option<Resume>,
    reply: Option<Resource>,
    write: Option<Write>,
    stopping: bool,
}

impl Child {
    fn stage(&self) -> &'static str {
        if self.stopping {
            "stopping"
        } else if self.resume.is_none() {
            "running"
        } else if self.reply.is_some() {
            "ready"
        } else {
            "waiting"
        }
    }
}

pub struct Host {
    id: usize,
    generation: usize,
    accepting: bool,
    parent: Option<Resource>,
    jobs: HashMap<Ticket, Child>,
    ready: VecDeque<Ticket>,
    pub log: Audit,
}

impl Host {
    pub fn new(id: usize) -> Self {
        let log = Audit::default();
        Self {
            id,
            generation: 0,
            accepting: true,
            parent: Some(Resource::acquire(Kind::Parent, &log)),
            jobs: HashMap::new(),
            ready: VecDeque::new(),
            log,
        }
    }

    pub fn submit(&mut self, slot: usize) -> Option<Ticket> {
        if !self.accepting || self.jobs.keys().any(|key| key.slot == slot) {
            return None;
        }
        self.generation += 1;
        let key = Ticket {
            owner: self.id,
            slot,
            generation: self.generation,
        };
        let log = self.log.clone();
        let job = Child {
            _lease: Resource::acquire(Kind::Child(key), &log),
            resume: Some(Box::new(move || {
                log.borrow_mut().resumes.push(key);
                Box::new(move || log.borrow_mut().writes.push(key))
            })),
            reply: None,
            write: None,
            stopping: false,
        };
        self.jobs.insert(key, job);
        Some(key)
    }

    pub fn notify(&mut self, key: Ticket) {
        let resource = Resource::acquire(Kind::Reply(key), &self.log);
        if let Some(job) = self.jobs.get_mut(&key)
            && job.reply.is_none()
        {
            job.reply = Some(resource);
            self.ready.push_back(key);
        }
        // All other cases release the unused resource on return.
    }

    pub fn dispatch(&mut self) {
        if let Some(key) = self.ready.pop_front() {
            let job = self.jobs.get_mut(&key).unwrap();
            let resume = job.resume.take().expect("resuming twice");
            job.write = Some(resume());
        }
    }

    fn retire(&mut self, key: Ticket) {
        self.ready.retain(|k| *k != key);
        self.jobs.remove(&key);
        if self.jobs.is_empty() && !self.accepting {
            self.parent = None;
        }
    }

    pub fn finish(&mut self, key: Ticket, success: bool) {
        if let Some(job) = self.jobs.get_mut(&key)
            && job.resume.is_none()
        {
            if success && !job.stopping {
                job.write.take().unwrap()();
            }
            self.retire(key);
        }
    }

    pub fn cancel(&mut self, key: Ticket) {
        if let Some(job) = self.jobs.get_mut(&key) {
            if job.resume.is_some() {
                self.retire(key);
            } else {
                job.stopping = true;
                job.write = None;
            }
        }
    }

    pub fn checkpoint(&mut self, key: Ticket) {
        if self.jobs.get(&key).is_some_and(|job| job.stopping) {
            self.retire(key);
        }
    }

    pub fn drain(&mut self) {
        self.accepting = false;
        if self.jobs.is_empty() {
            self.parent = None;
        }
    }

    pub fn abort(&mut self) {
        self.drain();
        for key in self.jobs.keys().copied().collect::<Vec<_>>() {
            self.cancel(key);
        }
    }

    pub fn stage(&self, key: Ticket) -> &'static str {
        self.jobs.get(&key).map_or("closed", Child::stage)
    }

    pub fn exited(&self) -> bool {
        self.parent.is_none()
    }

    pub fn verify_exit(&self) {
        assert!(self.exited() && self.jobs.is_empty() && self.ready.is_empty());
        let log = self.log.borrow();
        assert_eq!(log.acquired, log.released.len());
        let parent = log
            .released
            .iter()
            .position(|kind| *kind == Kind::Parent)
            .unwrap();
        // Late unsolicited replies can arrive even after the parent has gone.
        assert!(
            log.released[parent + 1..]
                .iter()
                .all(|kind| matches!(kind, Kind::Reply(_)))
        );
    }
}
