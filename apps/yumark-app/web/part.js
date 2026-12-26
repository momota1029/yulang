function loadPart(src) {
    return new Promise((resolve, reject) => {
        const script = document.createElement("script");
        script.src = src;
        script.onload = script.onerror = () => {
            script.remove();
            if (script.payload) resolve(script.payload);
            else reject();
        };
        document.head.append(script);
    });
}
