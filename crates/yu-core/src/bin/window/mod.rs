//! Run GPUI on the main thread only if a checked script really opens a window.
//! A suspended operation owns its reply. Closing the view drops the reply
//! even if the script was waiting for input or an animation frame.
mod audio;
mod keys;
pub(super) mod live;
mod paint;
mod raster;
mod view;

use std::{process::ExitCode, sync::mpsc, thread};

use async_channel::Receiver;
use gpui::QuitMode;
use paint::Picture;
use raster::Images;
use yu_core::effect::nominal::syntax::script::with_window_host;

type Outcome = Result<ExitCode, String>;
type Reply = mpsc::Sender<Result<String, String>>;

pub(super) fn run(script: fn() -> Outcome) -> Outcome {
    let (send, receive) = async_channel::bounded(1);
    let worker = thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut images = Images::default();
            let mut rules = live::Watch::default();
            with_window_host(
                move |message| {
                    if let Some(directory) = message.strip_prefix("watch_rules ") {
                        return Ok(rules.poll(directory));
                    }
                    if let Some(request) = message.strip_prefix("rule_value ") {
                        return Ok(rules.call(request));
                    }
                    if message == "close" {
                        rules = live::Watch::default();
                    }
                    // Loading an asset is independent of opening or painting a
                    // window. Only an explicit load may interpret a path.
                    if let Some(name) = message.strip_prefix("load_png ") {
                        return images.load(name);
                    }
                    if let Some(args) = message.strip_prefix("sheet_png ") {
                        return images.sheet(args);
                    }
                    let command = Command::parse(message, &images)?;
                    let (reply, output) = mpsc::channel();
                    if send.send_blocking((command, reply)).is_err() {
                        return Ok("closed".into());
                    }
                    output.recv().unwrap_or_else(|_| Ok("closed".into()))
                },
                script,
            )
        })
        .map_err(|e| e.to_string())?;
    if let Ok(first) = receive.recv_blocking() {
        dispatch(first, receive);
    }
    worker
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}

type Request = (Command, Reply);

fn dispatch(first: Request, receive: Receiver<Request>) {
    if !matches!(first.0, Command::Open(..)) {
        let _ = first.1.send(Err("window: expected an open window".into()));
        return;
    }
    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    if !["DISPLAY", "WAYLAND_DISPLAY"]
        .iter()
        .any(|key| std::env::var_os(key).is_some_and(|s| !s.is_empty()))
    {
        let _ = first
            .1
            .send(Err("window: no X11 or Wayland display available".into()));
        return;
    }
    gpui_platform::application()
        .with_quit_mode(QuitMode::Explicit)
        .run(move |cx| {
            cx.spawn(async move |cx| {
                let mut active = None;
                let mut next = Some(first);
                while let Some((command, reply)) = next {
                    match command {
                        Command::Open(width, height) => {
                            let result = if active.is_some() {
                                Err("window: a window is already open".into())
                            } else {
                                cx.update(|cx| view::open(width, height, cx)).map(|handle| {
                                    active = Some(handle);
                                    String::new()
                                })
                            };
                            let _ = reply.send(result);
                        }
                        Command::Close => {
                            if let Some(handle) = active.take() {
                                let _ = handle.update(cx, |_, window, _| window.remove_window());
                            }
                            let _ = reply.send(Ok(String::new()));
                        }
                        action => {
                            if let Some(handle) = active {
                                // A user close can race any pending request. A stale
                                // handle drops its reply just like a closed view.
                                let _ = handle.update(cx, |view, window, cx| {
                                    view.accept(action, reply, window, cx);
                                });
                            } else {
                                let _ = reply.send(Err("window: no open window".into()));
                            }
                        }
                    }
                    next = receive.recv().await.ok();
                }
                cx.update(|cx| cx.quit());
            })
            .detach();
        });
}

enum Command {
    Open(u16, u16),
    Present(Picture),
    Sound(audio::Voice),
    Click,
    Poll,
    Hover,
    Keys,
    Frame,
    Close,
}

impl Command {
    fn parse(message: &str, images: &Images) -> Result<Self, String> {
        let dimension = |raw: &str| {
            raw.parse::<u16>()
                .ok()
                .filter(|n| (1..=8192).contains(n))
                .ok_or("window: dimensions must be in 1..8192")
        };
        match message {
            "click" => Ok(Self::Click),
            "poll" => Ok(Self::Poll),
            "hover" => Ok(Self::Hover),
            "keys" => Ok(Self::Keys),
            "frame" => Ok(Self::Frame),
            "close" => Ok(Self::Close),
            _ => match message.split_once(' ') {
                Some(("tone", args)) => audio::Voice::tone(args).map(Self::Sound),
                Some(("wav", args)) => audio::Voice::wav(args).map(Self::Sound),
                Some(("open", dims)) => {
                    let (w, h) = dims
                        .split_once(' ')
                        .ok_or("window: expected width and height")?;
                    Ok(Self::Open(dimension(w)?, dimension(h)?))
                }
                Some(("present", drawing)) => {
                    let (dims, items) =
                        drawing.split_once('\t').ok_or("window: expected picture")?;
                    let (w, h) = dims
                        .split_once(' ')
                        .ok_or("window: expected picture size")?;
                    let scalar =
                        |s: &str| s.parse::<f32>().map_err(|_| "window: invalid picture size");
                    Picture::parse(scalar(w)?, scalar(h)?, items, images)
                        .map(Self::Present)
                        .map_err(|e| format!("window: {e}"))
                }
                _ => Err("window: unknown request".into()),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_requests_do_not_start_the_platform_or_replace_the_picture() {
        for invalid in [
            "open -1 100",
            "open 640 0",
            "open 1 2 3",
            "hover 1",
            "keys a",
            "frame 1",
            "present 2 2",
            "present 1 1\tbroken",
        ] {
            assert!(
                Command::parse(invalid, &Images::default()).is_err(),
                "{invalid:?}"
            );
        }
    }
}
