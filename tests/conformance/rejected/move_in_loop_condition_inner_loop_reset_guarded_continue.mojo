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
    while check(a^):
        if never_taken(): continue
        var j = 0
        while j < 1:
            a = Res(5, False)
            j += 1
        i += 1
    print(i)
