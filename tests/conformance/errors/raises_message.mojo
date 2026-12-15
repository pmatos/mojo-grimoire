def main():
    try:
        raise Error("hi", 3)
    except e:
        print(e)
