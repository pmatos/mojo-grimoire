def f(var a: Array[Int, 3]):
    print(a^.unsafe_get(a[0]))
def main():
    f([1, 2, 0])
