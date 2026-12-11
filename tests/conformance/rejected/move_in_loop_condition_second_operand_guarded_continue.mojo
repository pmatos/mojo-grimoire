def never_taken() -> Bool:
    return False


@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def take(var self) -> Bool:
        print("take", self.id)
        return self.go

    def __deinit__(deinit self):
        print("drop", self.id)


def check(var r: Res) -> Bool:
    print("check", r.id)
    return r.go


def main():
    var a = Res(1, True)
    var b = Res(5, True)
    var i = 0
    while check(a^) and check(b^):
        if never_taken(): continue
        a = Res(2 + i, True)
        i += 1
    print(i)
