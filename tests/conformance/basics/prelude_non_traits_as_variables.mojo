@fieldwise_init
struct Box(Movable):
    var open: Int


def scale(var String: Int, Int8: Int) -> Int:
    String = String * 2
    return String + Int8


def sort() -> Int:
    return 5


def main():
    var index = 1
    index += 2
    var std = [index]
    std[0] = std[0] + 1
    var b = Box(std[0])
    b.open = b.open + 1
    print(scale(b.open, sort()))
