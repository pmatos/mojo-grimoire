def never_taken() -> Bool:
    return False


@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct Holder(Movable):
    var r: Res
    var k: Int


def check(var r: Res) -> Bool:
    print("check", r.id)
    return r.go


def main():
    var h = Holder(Res(1, True), 7)
    var i = 0
    while check(h.r^):
        if never_taken(): continue
        i += 1
    print(i, h.k)
