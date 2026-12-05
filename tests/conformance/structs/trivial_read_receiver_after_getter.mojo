@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

    def __getitem__(mut self, i: Int) -> Int:
        self.x += 100
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.x = v

    def show2(self, t: Int):
        print(self.x, t)


def main():
    var a = R(1)
    a.show2(a[0])
    print(a.x)
