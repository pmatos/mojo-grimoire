def checked_port(port: Int) raises -> Int:
    if port <= 0 or port > 65535:
        raise Error("port out of range")
    return port


def connect(port: Int):
    try:
        var target = checked_port(port)
        print("connecting", target)
    except err:
        print("skipped", err)


def main():
    connect(8080)
    connect(70000)
