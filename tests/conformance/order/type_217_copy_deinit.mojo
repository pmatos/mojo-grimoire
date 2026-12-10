@fieldwise_init
struct R(TrivialRegisterPassable):
    var copy: Int
    def __deinit__(deinit self):
        pass

def main():
    print(1)
