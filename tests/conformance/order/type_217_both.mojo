@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

    def __deinit__(deinit self):
        print("bye")

def main():
    print(1)
