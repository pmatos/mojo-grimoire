@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def run(n: Int):
    var x = C(1)
    var i = 0
    while i < n:
        var y = C(2)
        var j = 0
        while j < n:
            y = C(j + 3)
            print("inner", j)
            j += 1
        x = C(y.id + 4)
        print("outer", i)
        i += 1
    print("end", x.id)


def main():
    run(0)
    run(1)
    run(2)
