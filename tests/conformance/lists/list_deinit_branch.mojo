@fieldwise_init
struct S(Copyable):
    var x: Int

    def __deinit__(deinit self):
        print(self.x)


def main():
    var xs: List[S] = [S(1), S(2)]
    var k = 0
    if k == 1:
        xs^.__deinit__()
    print(9)
