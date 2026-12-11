def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
@fieldwise_init
struct T(Movable):
    var x: Int

    def __deinit__(deinit self):
        var a = self.x
        print(f(a + 1))
def main():
    var t = T(1)
    print(t.x)
