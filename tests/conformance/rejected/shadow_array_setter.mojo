@fieldwise_init
struct S(Movable):
    var x: Int

    def __setitem__(mut self, i: Int, v: Int):
        self.x = v + i


def main():
    var Array = S(1)
    var x: Array[Int, 2]
    print(Array.x)
