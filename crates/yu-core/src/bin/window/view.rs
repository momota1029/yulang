use std::{collections::VecDeque, rc::Rc, time::Instant};

use gpui::{
    App, Bounds, ContentMask, Context, FocusHandle, KeyDownEvent, KeyUpEvent, MouseButton,
    MouseDownEvent, Pixels, Point, Size, Window, WindowBounds, WindowHandle, WindowOptions, canvas,
    div, point, prelude::*, px, rgb, size,
};

use super::{Command, Picture, Reply, audio::Speaker, keys::Keys};

pub(super) struct View {
    focus: FocusHandle,
    start: Instant,
    extent: Size<Pixels>,
    picture: Option<Rc<Picture>>,
    speaker: Speaker,
    keys: Keys,
    pointer_inside: bool,
    clicks: VecDeque<(u32, u32)>,
    waiting: Option<Reply>,
}

pub(super) fn open(width: u16, height: u16, cx: &mut App) -> Result<WindowHandle<View>, String> {
    let extent = size(px(width.into()), px(height.into()));
    let bounds = Bounds::centered(None, extent, cx);
    let handle = cx
        .open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                ..Default::default()
            },
            |window, cx| {
                window.set_window_title("Yulang");
                cx.new(|cx| {
                    let focus = cx.focus_handle();
                    focus.focus(window, cx);
                    cx.observe_window_activation(window, |view: &mut View, window, _| {
                        if !window.is_window_active() {
                            view.keys.blur();
                        }
                    })
                    .detach();
                    View {
                        focus,
                        start: Instant::now(),
                        extent,
                        picture: None,
                        speaker: Speaker::default(),
                        keys: Keys::default(),
                        pointer_inside: false,
                        clicks: VecDeque::new(),
                        waiting: None,
                    }
                })
            },
        )
        .map_err(|e| format!("window: {e}"))?;
    cx.activate(true);
    Ok(handle)
}

impl View {
    pub(super) fn accept(
        &mut self,
        action: Command,
        reply: Reply,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match action {
            Command::Sound(voice) => {
                self.speaker.play(voice, cx.background_executor());
                let _ = reply.send(Ok(String::new()));
            }
            Command::Present(picture) => {
                self.extent = picture.extent();
                self.picture = Some(Rc::new(picture));
                cx.notify();
                let _ = reply.send(Ok(String::new()));
            }
            Command::Keys => {
                let _ = reply.send(Ok(self.keys.sample()));
            }
            Command::Hover => {
                // GPUI retains the last position on exit. Remap at read time
                // because the viewport or picture may have changed since a move.
                let cursor = (self.pointer_inside && window.is_window_hovered())
                    .then(|| window.mouse_position());
                let _ = reply.send(Ok(hover_reply(self.extent, window.viewport_size(), cursor)));
            }
            Command::Click | Command::Poll => {
                if let Some((x, y)) = self.clicks.pop_front() {
                    let _ = reply.send(Ok(format!("{x} {y}")));
                } else if matches!(action, Command::Poll) {
                    let _ = reply.send(Ok("-1 -1".into()));
                } else {
                    self.waiting = Some(reply);
                }
            }
            Command::Frame => {
                let start = self.start;
                window.on_next_frame(move |_, _| {
                    let _ = reply.send(Ok(start.elapsed().as_millis().to_string()));
                });
            }
            Command::Open(..) | Command::Close => {
                unreachable!("window lifetime handled by the app")
            }
        }
    }

    fn press(&mut self, event: &MouseDownEvent, window: &mut Window, _: &mut Context<Self>) {
        self.pointer_inside = true;
        let Some((x, y)) = position(self.extent, window.viewport_size(), event.position) else {
            return;
        };
        if let Some(reply) = self.waiting.take() {
            let _ = reply.send(Ok(format!("{x} {y}")));
        } else if self.clicks.len() < 256 {
            self.clicks.push_back((x, y));
        }
    }
}

impl Render for View {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let picture = self.picture.clone();
        div()
            .size_full()
            .bg(rgb(0x111726))
            .track_focus(&self.focus)
            .on_key_down(cx.listener(|view, event: &KeyDownEvent, window, _| {
                if event.keystroke.key == "escape" {
                    window.remove_window();
                } else if !event.is_held {
                    view.keys.down(&event.keystroke.key);
                }
            }))
            .on_key_up(cx.listener(|view, event: &KeyUpEvent, _, _| {
                view.keys.up(&event.keystroke.key);
            }))
            .on_mouse_move(cx.listener(|view, _, _, _| view.pointer_inside = true))
            .on_mouse_exit(cx.listener(|view, _, _, _| view.pointer_inside = false))
            .on_mouse_down(MouseButton::Left, cx.listener(Self::press))
            .child(
                canvas(
                    |_, _, _| (),
                    move |bounds, (), window, cx| {
                        if let Some(picture) = picture {
                            let view = fit(picture.extent(), bounds);
                            window.with_content_mask(
                                Some(ContentMask { bounds: view }),
                                |window| {
                                    picture.paint(view, window, cx);
                                },
                            );
                        }
                    },
                )
                .size_full(),
            )
    }
}

fn fit(extent: Size<Pixels>, area: Bounds<Pixels>) -> Bounds<Pixels> {
    let scale = (area.size.width / extent.width).min(area.size.height / extent.height);
    let content = size(extent.width * scale, extent.height * scale);
    Bounds::new(
        area.origin
            + point(
                (area.size.width - content.width) * 0.5,
                (area.size.height - content.height) * 0.5,
            ),
        content,
    )
}

fn hover_reply(extent: Size<Pixels>, size: Size<Pixels>, cursor: Option<Point<Pixels>>) -> String {
    match cursor.and_then(|p| position(extent, size, p)) {
        Some((x, y)) => format!("{x} {y}"),
        None => "-1 -1".into(),
    }
}

fn position(extent: Size<Pixels>, size: Size<Pixels>, cursor: Point<Pixels>) -> Option<(u32, u32)> {
    let view = fit(extent, Bounds::new(Point::default(), size));
    let offset = cursor - view.origin;
    if offset.x < px(0.)
        || offset.y < px(0.)
        || offset.x >= view.size.width
        || offset.y >= view.size.height
    {
        return None;
    }
    Some((
        ((offset.x / view.size.width) * f32::from(extent.width)) as u32,
        ((offset.y / view.size.height) * f32::from(extent.height)) as u32,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hover_tracks_the_current_drawing_and_clears_on_exit_or_in_the_bars() {
        let drawing = size(px(640.), px(360.));
        let cursor = Some(point(px(200.5), px(100.5)));
        assert_eq!(hover_reply(drawing, drawing, cursor), "200 100");
        assert_eq!(
            hover_reply(drawing, size(px(1600.), px(720.)), cursor),
            "20 50"
        );
        assert_eq!(
            hover_reply(drawing, size(px(2000.), px(720.)), cursor),
            "-1 -1"
        );
        assert_eq!(hover_reply(drawing, drawing, None), "-1 -1");
    }

    #[test]
    fn bars_are_not_clickable_and_the_picture_scales_with_the_window() {
        let drawing = size(px(640.), px(360.));
        let wide = size(px(1600.), px(720.));
        let tall = size(px(1280.), px(1000.));
        assert_eq!(position(drawing, wide, point(px(159.), px(0.))), None);
        assert_eq!(
            position(drawing, wide, point(px(160.), px(0.))),
            Some((0, 0))
        );
        assert_eq!(position(drawing, wide, point(px(1440.), px(0.))), None);
        assert_eq!(
            position(drawing, tall, point(px(460.), px(500.))),
            Some((230, 180))
        );
        assert_eq!(position(drawing, tall, point(px(0.), px(860.))), None);
        assert_eq!(position(drawing, Size::default(), Point::default()), None);
    }
}
