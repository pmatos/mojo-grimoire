@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


    def bump(mut self, o: R):
        self.x += 5
        print(self.x, o.x)


def main():
    var a = R(1)
    a.bump(a)
    print(a.x)
