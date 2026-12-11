def never_taken() -> Bool:
    return False


@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def show(r: R):
    print(r.x)


def main():
    var a = R(1)
    _ = a^
    show(a)
    var i = 0
    while i < 2:
        if never_taken(): continue
        show(a^)
        i += 1
    print(a.x)
