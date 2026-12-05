@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


    def consume(var self):
        print("c", self.x)

    def show(self):
        print("s", self.x)


def main():
    var a = R(1)
    a^.consume()
    a^.show()
    print(a^.x)
    print(a.x)
