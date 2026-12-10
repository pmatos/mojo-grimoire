@fieldwise_init
struct Box(Movable):
    var Sized: Int


def scale(var Writer: Int, Comparable: Int) -> Int:
    Writer = Writer * 2
    return Writer + Comparable


def Absable() -> Int:
    return 5


def main():
    var Iterator = 1
    Iterator += 2
    var b = Box(Iterator)
    b.Sized = b.Sized + 1
    print(scale(b.Sized, Absable()))
