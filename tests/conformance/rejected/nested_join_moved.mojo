@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print(self.id)


def test(var x: C) -> Bool:
    return x.id > 0

def first():
    var i = 0
    var x = C(1)
    while i < 0:
        while test(x^):
            i += 1
            continue
        x = C(i)

def main():
    first()
    var y: C
    print(y.id)
