@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


    def show(self, mut o: R):
        o.x += 5
        print(self.x, o.x)


def main():
    var a = R(1)
    a.show(a)
    print(a.x)
