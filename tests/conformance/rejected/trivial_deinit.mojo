@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

    def __deinit__(deinit self):
        print("bye")

def main():
    var r = R(1)
    print(r.x)
