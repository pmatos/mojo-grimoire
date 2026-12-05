@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def make(var r: R) -> R:
    r.x += 1
    return r^


def main():
    var a = R(1)
    var b = make(a^)
    print(a.x, b.x)
