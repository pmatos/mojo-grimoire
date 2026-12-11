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
    var i = 0
    while i < 3:
        if never_taken(): continue
        while check(a^):
            a = Res(3, False)
        i += 1
    print(i)
