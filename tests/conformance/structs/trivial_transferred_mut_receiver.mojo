@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


    def bump(mut self):
        self.x += 1


def main():
    var a = R(1)
    a^.bump()
    print(a.x)
