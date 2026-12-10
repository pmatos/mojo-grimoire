@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

    def __del__(deinit self):
        print("bye")

def main():
    var r = R(1)
    print(r.x)
