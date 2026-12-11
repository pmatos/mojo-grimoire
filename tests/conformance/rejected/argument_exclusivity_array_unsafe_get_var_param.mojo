def f(var a: Array[Int, 3]):
    print(a.unsafe_get(a[1]))
def main():
    f([0, 0, 0])
