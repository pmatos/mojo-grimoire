@fieldwise_init
struct _S(Movable):
    var _i: Int


def __(x: Int) -> Int:
    return x + 1


def main():
    var s = _S(1)
    var _: Int = s._i
    print(__(s._i))
