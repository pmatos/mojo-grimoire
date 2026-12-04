@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


    def look(self, ref o: R):
        print(self.x + o.x)


def main():
    var a = R(1)
    a.look(a)
