@fieldwise_init
struct R(TrivialRegisterPassable):
    var rs: List[R]
    def __deinit__(deinit self):
        pass

def main():
    print(1)
