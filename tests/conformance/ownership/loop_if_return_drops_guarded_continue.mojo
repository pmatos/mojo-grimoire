def never_taken() -> Bool:
    return False


@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def show(r: Res):
    print("show", r.id)


def consume(var r: Res):
    print("consume", r.id)


def scan(limit: Int) -> Int:
    var a = Res(1)
    var b = Res(2)
    var i = 0
    while i < 5:
        if never_taken(): continue
        if i == limit:
            show(a)
            return i
        if i > 2:
            show(b)
        i += 1
    return -1


def main():
    print(scan(1))
    print(scan(4))
    print(scan(9))
