def never_taken() -> Bool:
    return False


@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def consume(var r: Res):
    print(r.id)


def main():
    var a = Res(1)
    var i = 0
    while i < 2:
        if never_taken(): continue
        consume(a^)
        i += 1
