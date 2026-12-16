def main():
    var r = range(3)
    try:
        print(next(r))
    finally:
        print("done")
