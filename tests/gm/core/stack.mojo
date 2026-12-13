def compress(mut events: List[Int], code: Int):
    if len(events) > 0 and events[len(events) - 1] == code:
        _ = events.pop()
    else:
        events.append(code)


def main():
    var events = List[Int]()
    compress(events, 7)
    compress(events, 8)
    compress(events, 8)
    compress(events, 9)
    print(events)
