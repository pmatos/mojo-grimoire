@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]
    def __deinit__(self):
        pass

def main():
    print(1)
