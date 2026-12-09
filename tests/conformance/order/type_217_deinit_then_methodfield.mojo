@fieldwise_init
struct R(TrivialRegisterPassable):
    def __deinit__(deinit self):
        pass
    var x: Int
    def x(self):
        pass

def main():
    print(1)
