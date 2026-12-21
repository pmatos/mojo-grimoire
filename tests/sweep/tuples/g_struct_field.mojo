@fieldwise_init
struct Box:
    var t: Tuple[Int, Bool]


def main():
    var b = Box((3, True))
    b.t[0] = 4
    print(b.t, b.t[1])
